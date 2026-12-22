use super::*;
use serde::ser::{SerializeMap, SerializeSeq};
use serde::{Serialize, Serializer};

pub(super) struct Wire<'a> {
    pub base: &'a serde_json::Value,
    pub model: &'a ModelView,
}
impl Serialize for Wire<'_> {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let entries = self.base.as_object().expect("view object");
        let mut map = serializer.serialize_map(Some(
            entries.len() + usize::from(self.model.graph.is_some()),
        ))?;
        let mut graph = self.model.graph.as_ref();
        for (key, value) in entries {
            if key.as_str() > "graph"
                && let Some(value) = graph.take()
            {
                map.serialize_entry("graph", &Graph(value, &self.model.names))?;
            }
            map.serialize_entry(key, value)?;
        }
        if let Some(value) = graph {
            map.serialize_entry("graph", &Graph(value, &self.model.names))?;
        }
        map.end()
    }
}
struct Graph<'a>(&'a StateGraph, &'a crate::modules::NameTable);
impl Serialize for Graph<'_> {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        let mut map = serializer.serialize_map(Some(5))?;
        map.serialize_entry("edges", &Edges(self.0, self.1))?;
        map.serialize_entry("initial", &self.0.initial)?;
        map.serialize_entry("properties", &Properties(self.0, self.1))?;
        map.serialize_entry("scenario", self.1.display(&self.0.scenario))?;
        map.serialize_entry("states", &Nodes(self.0, self.1))?;
        map.end()
    }
}
struct Pairs<'a>(&'a [(String, String)], &'a crate::modules::NameTable);
impl Serialize for Pairs<'_> {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        #[derive(Serialize)]
        struct Pair<'a> {
            name: &'a str,
            value: &'a str,
        }
        let mut seq = serializer.serialize_seq(Some(self.0.len()))?;
        for (name, value) in self.0 {
            seq.serialize_element(&Pair {
                name: self.1.display(name),
                value,
            })?;
        }
        seq.end()
    }
}
struct Edges<'a>(&'a StateGraph, &'a crate::modules::NameTable);
impl Serialize for Edges<'_> {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        #[derive(Serialize)]
        struct Edge<'a> {
            action: &'a str,
            arguments: Pairs<'a>,
            from: usize,
            marks: &'a [String],
            to: usize,
        }
        let mut seq = serializer.serialize_seq(Some(self.0.transitions.len()))?;
        for edge in &self.0.transitions {
            seq.serialize_element(&Edge {
                action: self.1.display(&edge.action),
                arguments: Pairs(&edge.arguments, self.1),
                from: edge.from,
                marks: &edge.marks,
                to: edge.to,
            })?;
        }
        seq.end()
    }
}
struct Nodes<'a>(&'a StateGraph, &'a crate::modules::NameTable);
impl Serialize for Nodes<'_> {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        #[derive(Serialize)]
        struct Node<'a> {
            deadlock: bool,
            id: usize,
            marks: &'a [String],
            values: Pairs<'a>,
        }
        let mut seq = serializer.serialize_seq(Some(self.0.nodes.len()))?;
        for (id, node) in self.0.nodes.iter().enumerate() {
            seq.serialize_element(&Node {
                deadlock: node.deadlock,
                id,
                marks: &node.marks,
                values: Pairs(&node.values, self.1),
            })?;
        }
        seq.end()
    }
}
struct Properties<'a>(&'a StateGraph, &'a crate::modules::NameTable);
impl Serialize for Properties<'_> {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        #[derive(Serialize)]
        struct Property<'a> {
            kind: &'a str,
            name: &'a str,
        }
        let mut seq = serializer.serialize_seq(Some(self.0.properties.len()))?;
        for (name, kind) in &self.0.properties {
            seq.serialize_element(&Property {
                kind,
                name: self.1.display(name),
            })?;
        }
        seq.end()
    }
}
