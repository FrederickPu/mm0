#!/bin/sh
# Stable entry point for the source-backed Prop value boundary.
exec sh "$(dirname "$0")/semantic-boundary-check.sh" prop
