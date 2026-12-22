import json
from pathlib import Path
import tempfile
import unittest

from scripts.tlc.tlc_graph import generated_fields
from scripts.conformance.validate_simple import graph


class SimpleMappingTests(unittest.TestCase):
    def test_generated_fields_follow_the_manifest(self):
        with tempfile.TemporaryDirectory() as folder:
            build = Path(folder)
            declarations = [
                {'name': 'published', 'generated': 'v_simple__published'},
                {'name': 'phase', 'generated': 'v_simple__phase'},
            ]
            manifest = build / 'manifest.json'
            manifest.write_text(json.dumps({'declarations': declarations}))
            self.assertEqual(generated_fields(build, ('phase', 'published')),
                             ('v_simple__phase', 'v_simple__published'))
            declarations.append({'name': 'phase', 'generated': 'v_other__phase'})
            manifest.write_text(json.dumps({'declarations': declarations}))
            with self.assertRaisesRegex(ValueError, 'expected one emitted state field'):
                generated_fields(build, ('phase',))

    def test_phase_model_values_are_qualified_and_flags_stay_boolean(self):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / 'graph.dot'
            names = ('v_simple__published', 'v_simple__observed', 'v_simple__phase')
            phases = {'simple__Phase_Simple__Publish': 'Publish'}
            flags = {'FALSE': 0, 'TRUE': 1}

            def write(flag, phase):
                label = '\n'.join(f'/\\ {name} = (0 :> {value})'
                                  for name, value in zip(names, (flag, 'TRUE', phase)))
                path.write_text(f"1 [label={json.dumps(label)},style = filled]\n")

            write('FALSE', 'simple__Phase_Simple__Publish')
            self.assertEqual(graph(path, names, phases, flags, 1)[0],
                             {(((0, 0),), ((0, 1),), ((0, 'Publish'),))})
            write('FALSE', 'foreign__Phase_Simple__Publish')
            with self.assertRaisesRegex(ValueError, 'unsupported value'):
                graph(path, names, phases, flags, 1)
            write('0', 'simple__Phase_Simple__Publish')
            with self.assertRaisesRegex(ValueError, 'unsupported value'):
                graph(path, names, phases, flags, 1)


if __name__ == '__main__':
    unittest.main()
