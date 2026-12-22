#!/usr/bin/env python3
"""Verify archived public bytes offline, or compare them to the pinned Git revision."""

import argparse
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import sys
from urllib.request import urlopen

ROOT = Path(__file__).resolve().parents[2]
MANIFEST = ROOT / 'examples/public/sources.json'


def git_blob(data):
    return hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()


def verify(manifest_path=MANIFEST, online=False):
    manifest_path = Path(manifest_path)
    manifest = json.loads(manifest_path.read_text(encoding='utf-8'))
    commit = manifest.get('upstream_git_commit', '')
    if manifest.get('format') != 2 or not re.fullmatch(r'[0-9a-f]{40}', commit or ''):
        raise ValueError('provenance requires format 2 and an immutable Git commit')
    if manifest['repository'] != 'https://github.com/tlaplus/Examples':
        raise ValueError('unexpected public source repository')
    tree = None
    if online:
        with urlopen(f'https://api.github.com/repos/tlaplus/Examples/git/commits/{commit}', timeout=30) as response:
            revision = json.load(response)
        if revision.get('sha') != commit:
            raise ValueError('upstream returned a different revision')
        tree_sha = revision['tree']['sha']
        with urlopen(f'https://api.github.com/repos/tlaplus/Examples/git/trees/{tree_sha}?recursive=1', timeout=30) as response:
            result = json.load(response)
        if result.get('truncated') or result.get('sha') != revision['tree']['sha']:
            raise ValueError('incomplete or mismatched upstream Git tree')
        tree = {entry['path']: entry for entry in result['tree']}
    seen = set()
    records = []
    for source in manifest['files']:
        local, upstream = source['path'], source['upstream_path']
        for path in (local, upstream):
            parts = PurePosixPath(path)
            if parts.is_absolute() or '..' in parts.parts or '\\' in path:
                raise ValueError(f'unsafe source path: {path}')
        if local in seen:
            raise ValueError(f'duplicate source path: {local}')
        seen.add(local)
        url = f'https://raw.githubusercontent.com/tlaplus/Examples/{commit}/{upstream}'
        if source['source_url'] != url:
            raise ValueError(f'source URL is not pinned to the recorded revision: {local}')
        data = (manifest_path.parent / local).read_bytes()
        if hashlib.sha256(data).hexdigest() != source['sha256'] or git_blob(data) != source['git_blob_sha1']:
            raise ValueError(f'public source bytes changed: {local}')
        if online:
            entry = tree.get(upstream, {})
            if entry.get('type') != 'blob' or entry.get('sha') != source['git_blob_sha1']:
                raise ValueError(f'file is not the recorded blob at the revision: {upstream}')
            with urlopen(url, timeout=30) as response:
                if response.read() != data:
                    raise ValueError(f'upstream raw bytes differ: {upstream}')
        records.append({'path': local, 'sha256': source['sha256'], 'git_blob_sha1': source['git_blob_sha1']})
    if not records:
        raise ValueError('empty public source manifest')
    adaptations = []
    for source in manifest.get('adaptations', []):
        path = PurePosixPath(source['path'])
        if path.is_absolute() or '..' in path.parts or '\\' in source['path']:
            raise ValueError('unsafe adaptation path')
        if source['upstream'] not in seen or not source['changes']:
            raise ValueError('adaptation must name an archived upstream source and its changes')
        if hashlib.sha256((manifest_path.parent / path).read_bytes()).hexdigest() != source['sha256']:
            raise ValueError(f'reference adaptation changed: {path}')
        adaptations.append(source)
    return {'commit': commit, 'online': online, 'files': records,
            'adaptations': adaptations, 'passed': True}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--online', action='store_true')
    parser.add_argument('--out', type=Path)
    args = parser.parse_args()
    report = verify(online=args.online)
    if args.out:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(json.dumps(report, indent=2) + '\n', encoding='utf-8')
    print(f'Public provenance PASS: {len(report["files"])} files at {report["commit"]} ({"online" if args.online else "offline"})')


if __name__ == '__main__':
    try:
        main()
    except (ValueError, OSError) as error:
        print(error, file=sys.stderr)
        raise SystemExit(1)
