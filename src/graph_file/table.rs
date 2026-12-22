use super::ROW_GROUP;
use parquet::basic::{Compression, LogicalType, Repetition, Type as PhysicalType, ZstdLevel};
use parquet::column::reader::{ColumnReader, ColumnReaderImpl};
use parquet::data_type::{ByteArray, ByteArrayType, DataType, Int32Type, Int64Type};
use parquet::errors::ParquetError;
use parquet::file::properties::WriterProperties;
use parquet::file::reader::{FileReader, SerializedFileReader};
use parquet::file::writer::SerializedFileWriter;
use parquet::schema::types::{ColumnPath, Type};
use std::collections::HashMap;
use std::{fs::File, ops::Range, path::Path, sync::Arc};

#[derive(Clone, Copy)]
pub(super) enum Kind {
    Id,
    Int32,
    Int64,
    Text,
}

pub(super) struct Field<'a> {
    pub name: &'a str,
    pub kind: Kind,
    pub optional: bool,
    pub dictionary: bool,
}

#[derive(Default)]
pub(super) struct Batch {
    pub int32: Vec<i32>,
    pub int64: Vec<i64>,
    pub text: Vec<ByteArray>,
    pub levels: Vec<i16>,
}

impl Batch {
    fn clear(&mut self) {
        self.int32.clear();
        self.int64.clear();
        self.text.clear();
        self.levels.clear();
    }
}

pub(super) fn write(
    file: &Path,
    fields: &[Field],
    rows: usize,
    mut fill: impl FnMut(usize, Range<usize>, &mut Batch) -> Result<(), String>,
) -> Result<(), String> {
    let error = |error: ParquetError| format!("cannot write {}: {error}", file.display());
    let mut properties =
        WriterProperties::builder().set_compression(Compression::ZSTD(ZstdLevel::default()));
    let mut types = Vec::with_capacity(fields.len());
    for field in fields {
        let repetition = if field.optional {
            Repetition::OPTIONAL
        } else {
            Repetition::REQUIRED
        };
        let (physical, logical) = match field.kind {
            Kind::Id => (PhysicalType::INT32, Some(LogicalType::integer(32, false))),
            Kind::Int32 => (PhysicalType::INT32, None),
            Kind::Int64 => (PhysicalType::INT64, None),
            Kind::Text => (PhysicalType::BYTE_ARRAY, Some(LogicalType::String)),
        };
        let built = Type::primitive_type_builder(field.name, physical)
            .with_repetition(repetition)
            .with_logical_type(logical)
            .build()
            .map_err(error)?;
        types.push(Arc::new(built));
        let path = ColumnPath::new(vec![field.name.to_owned()]);
        properties = properties.set_column_dictionary_enabled(path, field.dictionary);
    }
    let schema = Type::group_type_builder("graph")
        .with_fields(types)
        .build()
        .map_err(error)?;
    let out = File::create(file).map_err(|io| format!("cannot write {}: {io}", file.display()))?;
    let mut writer = SerializedFileWriter::new(out, Arc::new(schema), Arc::new(properties.build()))
        .map_err(error)?;
    let mut batch = Batch::default();
    let mut start = 0;
    while start < rows {
        let end = (start + ROW_GROUP).min(rows);
        let mut group = writer.next_row_group().map_err(error)?;
        let mut column = 0;
        while let Some(mut cells) = group.next_column().map_err(error)? {
            batch.clear();
            fill(column, start..end, &mut batch)?;
            let field = &fields[column];
            let levels = field.optional.then_some(&batch.levels[..]);
            match field.kind {
                Kind::Id | Kind::Int32 => {
                    cells
                        .typed::<Int32Type>()
                        .write_batch(&batch.int32, levels, None)
                }
                Kind::Int64 => cells
                    .typed::<Int64Type>()
                    .write_batch(&batch.int64, levels, None),
                Kind::Text => cells
                    .typed::<ByteArrayType>()
                    .write_batch(&batch.text, levels, None),
            }
            .map_err(error)?;
            cells.close().map_err(error)?;
            column += 1;
        }
        group.close().map_err(error)?;
        start = end;
    }
    writer.close().map_err(error)?;
    Ok(())
}

pub(super) enum Decode<'a> {
    Number,
    Int(&'a HashMap<i64, u32>),
    Text(&'a HashMap<Vec<u8>, u32>),
}

pub(super) fn read(
    file: &Path,
    columns: &[(&str, Decode)],
    rows: usize,
    mut put: impl FnMut(usize, usize, Option<u32>) -> Result<(), String>,
) -> Result<(), String> {
    let error = |error: &dyn std::fmt::Display| format!("cannot read {}: {error}", file.display());
    let opened = File::open(file).map_err(|io| error(&io))?;
    let reader = SerializedFileReader::new(opened).map_err(|parquet| error(&parquet))?;
    let schema = reader.metadata().file_metadata().schema_descr_ptr();
    if schema.num_columns() != columns.len() {
        let (found, wanted) = (schema.num_columns(), columns.len());
        return Err(error(&format!("{found} columns, not {wanted}")));
    }
    for (at, (name, _)) in columns.iter().enumerate() {
        let found = schema.column(at).name().to_owned();
        if found != *name {
            return Err(error(&format!("column {at} is {found:?}, not {name:?}")));
        }
    }
    let found = reader.metadata().file_metadata().num_rows();
    if !columns.is_empty() && usize::try_from(found).ok() != Some(rows) {
        return Err(error(&format!("{found} rows, not {rows}")));
    }
    let (mut levels, mut cells) = (Vec::new(), Vec::new());
    let mut first = 0;
    for group in 0..reader.num_row_groups() {
        let group = reader
            .get_row_group(group)
            .map_err(|parquet| error(&parquet))?;
        let count = usize::try_from(group.metadata().num_rows()).unwrap_or_default();
        if first + count > rows {
            return Err(error(&format!("more than {rows} rows")));
        }
        for (column, (name, decode)) in columns.iter().enumerate() {
            let reader = group
                .get_column_reader(column)
                .map_err(|parquet| error(&parquet))?;
            let optional = schema.column(column).max_def_level() > 0;
            let mut chunk = Chunk {
                count,
                first,
                optional,
                levels: &mut levels,
                cells: &mut cells,
            };
            match (reader, decode) {
                (ColumnReader::Int32ColumnReader(reader), Decode::Number) => {
                    chunk.read(reader, |cell: &i32| Some(*cell as u32))
                }
                (ColumnReader::Int64ColumnReader(reader), Decode::Int(map)) => {
                    chunk.read(reader, |cell: &i64| map.get(cell).copied())
                }
                (ColumnReader::ByteArrayColumnReader(reader), Decode::Text(map)) => {
                    chunk.read(reader, |cell: &ByteArray| map.get(cell.data()).copied())
                }
                _ => Err("has another type".into()),
            }
            .map_err(|fault| error(&format!("column {name:?} {fault}")))?;
            for (at, cell) in cells.iter().enumerate() {
                put(column, first + at, *cell)?;
            }
        }
        first += count;
    }
    Ok(())
}

struct Chunk<'a> {
    count: usize,
    first: usize,
    optional: bool,
    levels: &'a mut Vec<i16>,
    cells: &'a mut Vec<Option<u32>>,
}

impl Chunk<'_> {
    fn read<T: DataType>(
        &mut self,
        mut reader: ColumnReaderImpl<T>,
        map: impl Fn(&T::T) -> Option<u32>,
    ) -> Result<(), String> {
        let mut values: Vec<T::T> = Vec::with_capacity(self.count);
        self.levels.clear();
        self.cells.clear();
        let mut read = 0;
        while read < self.count {
            let levels = self.optional.then_some(&mut *self.levels);
            let (records, _, _) = reader
                .read_records(self.count - read, levels, None, &mut values)
                .map_err(|parquet| parquet.to_string())?;
            if records == 0 {
                break;
            }
            read += records;
        }
        let found = if self.optional {
            self.levels.len()
        } else {
            values.len()
        };
        if read != self.count || found != self.count {
            return Err("ends early".into());
        }
        let mut present = values.iter();
        for at in 0..self.count {
            if self.optional && self.levels[at] == 0 {
                self.cells.push(None);
                continue;
            }
            let Some(value) = present.next() else {
                return Err("ends early".into());
            };
            let Some(number) = map(value) else {
                let row = self.first + at;
                return Err(format!("has a cell in row {row} that {}", NOT_A_VALUE));
            };
            self.cells.push(Some(number));
        }
        Ok(())
    }
}

pub(super) const NOT_A_VALUE: &str = "is not one of the values in meta.json";
