// Each test starts a fresh dev server. Closing the pipe also covers abrupt test-worker exit.
import { server } from '../dev';

try {
  console.log(String(server.port));
  await new Response(Bun.stdin.stream()).text();
} finally {
  await server.stop(true);
}
