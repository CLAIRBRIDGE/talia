from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
JAVA_STACK_ARGUMENT = (ROOT / "tool-stack.conf").read_text(encoding="utf-8").strip()
