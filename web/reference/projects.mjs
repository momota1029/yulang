// Each tutorial supplies its own complete program in a single yulang-fragment.
export const tutorials = {
  "first-chart": "rooms.yu",
  "first-sync": "echo.yu",
  "first-document": "report.yu",
  "first-game": "target.yu",
  "first-music": "chord.yu",
  "first-video": "scene.yu",
};

// A reference chapter can also provide a complete program for the gallery.
export const projects = { ...tutorials, sprites: "gems.yu" };
