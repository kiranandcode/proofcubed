<p align="center"><img width="480" src="docs/images/logo.svg" alt="ProofCubed, a cubical pig perched on a field notebook"></p>
<h1 align="center">ProofCubed</h1>

A native voxel survival game written in Lean. Mine a tree, craft a pick, lay a railway. Point at something in the world and press **V** to read a theorem about how it behaves.

![A first-person view of the world in ProofCubed](docs/images/overworld.png)

## Setup

Install Elan, a C compiler, SDL3 development headers, zlib development headers and pkg-config. Elan picks up the Lean version from the checkout. The native renderer uses Metal on macOS and Vulkan on Linux.

From the repository root, run

```sh
lake build
lake exe proofcubed
```

Choose **New Game**, then click the window to look around. A log makes four planks. Arrange four planks in the inventory grid to make a crafting table. Place the table and use it to open the larger grid.

| Control | Action |
| --- | --- |
| WASD, mouse, Space | Move, look, jump |
| Hold left click | Mine the targeted block |
| Right click | Use a block or place the selected item |
| I, 1–9 | Open the inventory, select a hotbar slot |
| Q, Ctrl+Q | Throw an item or the selected stack |
| F5 | Change camera |
| V, then Tab | Open the field notebook, then inspect the Lean statement |
| Esc | Close a menu or pause the game |

## What does Lean prove?

Suppose a rule places a plank. The concrete game state knows which cell you clicked and exactly how many planks you have. The inventory analysis remembers just an interval. If you started with exactly three planks, the abstract result is `[2, 3]`. Placement can use one plank or fail and leave the stack alone.

`transfer_sound` proves that the count after a concrete step lies in that interval. `analyze_sound` extends this to any sequence of actions in the rule language. If the upper bound reaches zero, `place_after_empty_bound` proves that placing that material leaves the entire rule state unchanged. [Lean statements and proofs](Voxel/Analysis.lean)

![The in-game field notebook](docs/images/notebook.png)

The bounded model checker asks a different question. Given a list of allowed rules, a starting state, a goal and a move limit, can any play reach the goal? A successful search returns the moves. Lean proves replay reaches the goal, and that search finds a witness whenever one exists within the limit. [Search and replay](Voxel/ModelCheck.lean)

After the first build you can check either proof file directly.

```sh
lake env lean Voxel/Analysis.lean
lake env lean Voxel/ModelCheck.lean
```

## Project structure

| Path | Contents |
| --- | --- |
| [Voxel/Rules.lean](Voxel/Rules.lean) | Mining, placement and crafting transitions |
| [Voxel/Simulation.lean](Voxel/Simulation.lean) | The game tick |
| [Voxel/SlotProofs.lean](Voxel/SlotProofs.lean) | Inventory stack accounting |
| [Voxel/FieldNotebook.lean](Voxel/FieldNotebook.lean) | The in-game proof notebook |
| [native/](native/) | SDL3 window, input, audio and GPU bindings |
| [assets/creatures/](assets/creatures/) | Creature and player artwork |

## Artwork

Animal textures come from VoxeLibre and the player skin from Minetest Game. The credits list the artists, source revisions, adaptations and licenses for each file. [Artwork credits](assets/creatures/NOTICE.md)

## License

ProofCubed’s code is licensed under [Apache-2.0](LICENSE). The creature and player textures retain the Creative Commons licenses in the [artwork credits](assets/creatures/NOTICE.md). Those credits also apply to the textures visible in the screenshots.
