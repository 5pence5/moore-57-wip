#!/bin/bash
# Builds the theorems on small patterns (about 30 minutes, 12 GB of memory). The search files are built two at a
# time and the 14-point files one at a time, because of the memory they need. They are not part of the default build.
set -e
lake build PetersenParity.Forced.Seeds PetersenParity.Forced.Table13 PetersenParity.Forced.Table16 PetersenParity.Forced.Targets14
files() { ls PetersenParity/Forced | sed -n "s/^\($1_[0-9]*\)\.lean\$/PetersenParity.Forced.\1/p"; }
files 'Run1[36]' | xargs -P2 -n1 lake build
files Steps14 | xargs -n1 lake build
lake build PetersenParity.Forced.Final PetersenParity.Forced.Final14 PetersenParity.Forced.Large
lake env lean CheckForced.lean
