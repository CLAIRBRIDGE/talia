"""Convert an explicit talia check --graph-dir export to the page's compact graph format.

Run with uv run --with duckdb dev-flow.py <graph directory> <output.json>.
Only use a graph from the same checkout and source as the preview.
"""

import json
import sys
from pathlib import Path

import duckdb


def read_graph(folder):
    data = json.loads((folder / "meta.json").read_text())
    if data["schema"] != "talia-graph-v1":
        raise ValueError("Expected a talia-graph-v1 graph")
    graph = {k: data[k] for k in ("variables", "paths", "values", "initial", "actions")}
    indexes = []
    for column, values in zip(data["columns"], graph["values"], strict=True):
        cells = column.get("texts", values)
        if column["encoding"] == "json":
            raise ValueError("Decision flow currently needs scalar columns")
        indexes.append({v: i for i, v in enumerate(cells)})
    states = duckdb.read_parquet(str(folder / "states.parquet"))
    if states.columns != [c["name"] for c in data["columns"]]:
        raise ValueError("State columns differ from the graph metadata")
    graph["states"] = [
        [None if v is None else index[v] for index, v in zip(indexes, row, strict=True)]
        for row in states.fetchall()
    ]
    actions = {(item["action"], item["line"]): i for i, item in enumerate(graph["actions"])}
    graph["edges"] = []
    for start, end, action, line in duckdb.read_parquet(str(folder / "steps.parquet")).fetchall():
        graph["edges"].extend([start, end, actions[action, line]])
    if len(graph["states"]) != data["states"] or len(graph["edges"]) != 3 * data["steps"]:
        raise ValueError("Incomplete graph export")
    return {"run": data["run"], "graph": graph}


if __name__ == "__main__":
    Path(sys.argv[2]).write_text(json.dumps(read_graph(Path(sys.argv[1])), separators=(",", ":")))
