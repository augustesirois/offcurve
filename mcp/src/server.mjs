#!/usr/bin/env node
// The local offcurve MCP server, over stdio. The hosted one is at https://offcurve.trade/mcp.
import { StdioServerTransport } from '@modelcontextprotocol/sdk/server/stdio.js'
import { createServer } from './tools.mjs'

await createServer().connect(new StdioServerTransport())
