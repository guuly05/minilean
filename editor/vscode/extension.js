const vscode = require('vscode');
const { spawn } = require('child_process');

function activate(context) {
  const diagnostics = vscode.languages.createDiagnosticCollection('minilean');
  const running = new Map();

  function check(document) {
    if (document.languageId !== 'minilean' || document.uri.scheme !== 'file') return;
    const folder = vscode.workspace.getWorkspaceFolder(document.uri);
    if (!folder || !vscode.workspace.isTrusted) return;
    const key = document.uri.toString();
    const previous = running.get(key);
    if (previous) previous.kill();
    const child = spawn('lake', ['exe', 'minilean', document.uri.fsPath], {
      cwd: folder.uri.fsPath, windowsHide: true
    });
    running.set(key, child);
    let output = '';
    child.stderr.on('data', data => { output += data.toString(); });
    child.on('error', error => {
      if (running.get(key) !== child) return;
      running.delete(key);
      vscode.window.showErrorMessage(`MiniLean could not start Lake: ${error.message}`);
    });
    child.on('close', code => {
      if (running.get(key) !== child) return;
      running.delete(key);
      const issues = [];
      for (const line of output.split(/\r?\n/)) {
        const match = line.match(/^(.+?):(\d+):(\d+): error: (.*)$/);
        if (!match) continue;
        const row = Math.max(0, Number(match[2]) - 1);
        const col = Math.max(0, Number(match[3]) - 1);
        if (row >= document.lineCount) continue;
        const end = document.lineAt(row).text.length;
        const start = Math.min(col, end);
        issues.push(new vscode.Diagnostic(new vscode.Range(row, start, row, Math.max(start, end)), match[4]));
      }
      diagnostics.set(document.uri, issues);
      if (code && !issues.length) vscode.window.showErrorMessage(output.trim() || 'MiniLean check failed.');
    });
  }

  const hover = vscode.languages.registerHoverProvider('minilean', {
    provideHover(document, position) {
      const line = document.lineAt(position.line).text;
      const match = line.match(/^\s*(?:fo\s+)?theorem\s+([\w]+)\s*:\s*(.*?)\s*:=/);
      if (!match) return;
      const content = new vscode.MarkdownString();
      content.appendText(`Goal for ${match[1]}`);
      content.appendCodeblock(match[2], 'minilean');
      return new vscode.Hover(content);
    }
  });
  context.subscriptions.push(diagnostics, hover,
    vscode.workspace.onDidSaveTextDocument(check),
    vscode.commands.registerCommand('minilean.checkFile', async () => {
      const document = vscode.window.activeTextEditor?.document;
      if (!document) return;
      if (document.isDirty && !(await document.save())) return;
      check(document);
    }),
    { dispose() { for (const child of running.values()) child.kill(); running.clear(); } });
}

function deactivate() {}
module.exports = { activate, deactivate };
