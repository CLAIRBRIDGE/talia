use crate::support;
use std::{
    fs,
    process::Command,
    time::{Duration, SystemTime, UNIX_EPOCH},
};
use talia::{backend, check, parser, trace};

mod tool_tlc;
