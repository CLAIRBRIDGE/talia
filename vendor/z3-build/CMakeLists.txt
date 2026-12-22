cmake_minimum_required(VERSION 3.26)
project(TaliaZ3 NONE)

if(NOT EXISTS "${CMAKE_CURRENT_SOURCE_DIR}/../z3/CMakeLists.txt")
  message(FATAL_ERROR "The pinned Z3 source is missing; run `git submodule update --init` from the repository root.")
endif()

add_subdirectory(../z3 z3)
