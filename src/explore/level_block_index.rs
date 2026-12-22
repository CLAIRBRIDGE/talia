use super::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::explore) struct BlockAt {
    pub(in crate::explore) first_id: u64,
    pub(in crate::explore) first_position: u64,
    pub(in crate::explore) offset: u64,
    pub(in crate::explore) records_bytes: u32,
}

impl LevelFile {
    pub(in crate::explore) fn path(&self) -> &std::path::Path {
        &self.path
    }

    pub(in crate::explore) fn read_positions(
        &self,
        positions: &[u64],
    ) -> Result<Vec<(u64, usize, EncodedState)>, String> {
        let mut file = None;
        let mut buffer = Vec::new();
        let mut decoder = codec::Decoder::default();
        let mut found = Vec::with_capacity(positions.len());
        let mut at = 0;
        while at < positions.len() {
            let position = positions[at];
            if position >= self.waiting as u64 {
                return Err(damaged(
                    &self.path,
                    format!("it has no waiting state at position {position}"),
                ));
            }
            let block = self
                .blocks
                .partition_point(|block| block.first_position <= position)
                .checked_sub(1)
                .ok_or_else(|| damaged(&self.path, "its block index has no first block"))?;
            let end = self
                .blocks
                .get(block + 1)
                .map_or(self.bytes, |next| next.offset);
            let file = match &mut file {
                Some(file) => file,
                None => file.insert(File::open(&self.path).map_err(|error| {
                    format!(
                        "cannot open native level file {}: {error}",
                        self.path.display()
                    )
                })?),
            };
            let place = self.blocks[block];
            file.seek(SeekFrom::Start(place.offset))
                .map_err(|e| damaged(&self.path, e))?;
            let next_id = self
                .blocks
                .get(block + 1)
                .map_or(self.end_id as u64, |next| next.first_id);
            let states = checked_block(
                file,
                &self.path,
                place,
                next_id - place.first_id,
                end - place.offset,
                &mut buffer,
                &mut decoder,
            )?;
            let first = self.blocks[block].first_position;
            let before = at;
            while at < positions.len() {
                let index = (positions[at] - first) as usize;
                let Some((id, state)) = states.get(index) else {
                    break;
                };
                found.push((positions[at], *id, state.clone()));
                at += 1;
            }
            if at == before {
                return Err(damaged(
                    &self.path,
                    format!(
                        "the block that its index names has no waiting state at position {position}"
                    ),
                ));
            }
        }
        Ok(found)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_block_index_reads_each_position_and_finds_a_damaged_block() {
        let folder = std::env::temp_dir().join(format!(
            "talia-level-index-{}-{}",
            std::process::id(),
            SPILL_ID.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&folder).unwrap();
        let path = folder.join("level.log");
        let mut writer = LevelWriter::create(path.clone(), 10, false).unwrap();
        let big = vec![7u8; 300 * 1024];
        for id in 10..40 {
            let mut state = big.clone();
            state[0] = id as u8;
            let flags = if id % 3 == 0 { 0 } else { QUEUED };
            let bytes = if flags == 0 { &[][..] } else { &state[..] };
            writer.push(id, flags, bytes, &mut |_| Ok(())).unwrap();
        }
        let file = writer.finish(&mut |_| Ok(())).unwrap();
        assert!(file.blocks.len() > 3, "{:?}", file.blocks);
        let waiting: Vec<usize> = (10..40).filter(|id| id % 3 != 0).collect();
        let positions = [0u64, 1, 7, 8, 19];
        let found = file.read_positions(&positions).unwrap();
        for (position, id, state) in &found {
            assert_eq!(*id, waiting[*position as usize]);
            assert_eq!(state.as_bytes()[0], *id as u8);
        }
        assert_eq!(found.len(), positions.len());
        assert!(file.read_positions(&[waiting.len() as u64]).is_err());
        let mut bytes = fs::read(&path).unwrap();
        let block = file.blocks[file.blocks.partition_point(|b| b.first_position <= 8) - 1];
        bytes[block.offset as usize + 100] ^= 1;
        fs::write(&path, bytes).unwrap();
        let error = file.read_positions(&[8]).unwrap_err();
        assert!(error.contains("wrong checksum"), "{error}");
        assert!(file.read_positions(&[0]).is_ok());
        fs::remove_dir_all(folder).unwrap();
    }

    #[test]
    fn a_block_with_no_waiting_state_and_an_index_that_names_too_many() {
        let folder = std::env::temp_dir().join(format!(
            "talia-level-index-{}-{}",
            std::process::id(),
            SPILL_ID.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&folder).unwrap();
        let mut writer = LevelWriter::create(folder.join("level.log"), 0, false).unwrap();
        let big = vec![7u8; 300 * 1024];
        let last = 3 + 450_000;
        for id in 0..last + 3 {
            let waits = !(3..last).contains(&id);
            let mut state = big.clone();
            state[0] = id as u8;
            let (flags, bytes) = if waits {
                (QUEUED, &state[..])
            } else {
                (0, &[][..])
            };
            writer.push(id, flags, bytes, &mut |_| Ok(())).unwrap();
        }
        let mut file = writer.finish(&mut |_| Ok(())).unwrap();
        let empty = file
            .blocks
            .windows(2)
            .filter(|pair| pair[0].first_position == pair[1].first_position)
            .count();
        assert!(empty > 0, "{:?}", file.blocks);
        let found = file.read_positions(&[2, 3, 5]).unwrap();
        let ids: Vec<usize> = found.iter().map(|(_, id, _)| *id).collect();
        assert_eq!(ids, [2, last, last + 2]);
        let end = file.blocks.len() - 1;
        file.blocks[end].first_position += 2;
        let error = file.read_positions(&[3]).unwrap_err();
        assert!(error.contains("no waiting state at position 3"), "{error}");
        fs::remove_dir_all(folder).unwrap();
    }
}
