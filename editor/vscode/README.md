# MiniLean for VS Code

The extension highlights `.mlean` and `.minilean` files, shows the declared
goal when you hover over a theorem, and reports checker diagnostics on save.
Use **MiniLean: Check File** from the command palette to check a file manually.

Open the repository in VS Code and run the **Run MiniLean editor support**
launch configuration. In the extension development window, open
`examples/identity.mlean`. Install Lean and Lake through Elan first. The
extension runs `lake exe minilean` from the workspace folder containing the
file, so open the MiniLean repository as the workspace.

Existing `.ml` examples can be opened as MiniLean by selecting the language
mode in the status bar. The extension leaves `.ml` associated with its usual
language by default.

Checking runs the local Lake executable and requires a trusted workspace.
Hover displays the declaration's goal. The checker currently reports proof
errors at the start of the proof term.
