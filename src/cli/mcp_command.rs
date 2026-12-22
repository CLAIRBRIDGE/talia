use super::*;

#[derive(Args)]
pub(super) struct McpArgs {
    /// Entry Talia source; dependencies are loaded through `use`. Without it, the session starts with no model
    /// and the agent opens one with the open tool.
    #[arg(value_name = "ENTRY")]
    pub(super) entry: Option<PathBuf>,
    /// The folder under which the open tool takes files. Default: the folder of ENTRY, or the current folder.
    #[arg(long, value_name = "DIR")]
    pub(super) root: Option<PathBuf>,
    /// Local HTTP port of the workbench page of this session; the next nine ports are tried when
    /// it is in use.
    #[arg(long, value_parser = port, default_value_t = 4870, value_name = "N")]
    pub(super) port: u16,
    /// The address of the workbench page: an IP address of this machine, or localhost. Not a host name or a
    /// wildcard. On an address other than loopback every host that can reach it can use the page, which has no login.
    #[arg(long, value_parser = host, default_value = "127.0.0.1", value_name = "ADDR")]
    pub(super) host: std::net::IpAddr,
    /// Engine for checks.
    #[arg(long, value_enum, default_value_t = ServeEngine::Native)]
    pub(super) engine: ServeEngine,
    /// Memory budget in MB of each native check, as `talia check --memory-limit` takes it.
    #[arg(long, value_parser = positive_usize, value_name = "MB")]
    pub(super) memory_limit: Option<usize>,
}

pub(super) fn run_mcp(args: McpArgs) -> Result<(), String> {
    if let Some(entry) = &args.entry
        && entry.extension().and_then(|extension| extension.to_str()) != Some("tal")
    {
        return Err(format!("expected .tal source: {}", entry.display()));
    }
    let engine = match args.engine {
        ServeEngine::Native => serve::Engine::Native,
        ServeEngine::Tlc => serve::Engine::Tlc,
    };
    talia::mcp::run(
        args.entry,
        args.root,
        engine,
        ((args.host, args.port), args.memory_limit),
    )
}
