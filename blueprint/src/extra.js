/* Additions to plasTeX's blueprint pages: the site navigation, a filter for the contents, and
 * tooltips and keyboard handling for the icons and pop-ups. */
$(function () {
  // The dependency graph page also loads this file; its template has its own header
  if ($("#dep-toolbar").length) return;

  // Site navigation, as on the home page
  if (!$("#doc_title").length) $("body > header").append('<h1 id="doc_title"><a>ControlLib</a></h1>');
  $("#doc_title a").attr("href", "../");
  $("body > header").append(
    '<nav class="site-nav" aria-label="Site">' +
      '<a href="index.html" aria-current="page">Blueprint</a>' +
      '<a href="dep_graph_document.html">Dependency graph</a>' +
      '<a href="../docs/">API docs</a>' +
      '<a href="../blueprint.pdf">PDF</a>' +
      '<a href="https://github.com/AnandGokhale/ControlLib">GitHub</a>' +
    "</nav>");

  // Contents filter: keep the entries that match, with their ancestors
  const $toc = $("nav.toc");
  const $input = $('<input type="search" placeholder="Filter contents" aria-label="Filter contents">');
  const $none = $('<p class="toc-none" hidden>No matching section</p>');
  $toc.prepend($('<div class="toc-filter">').append($input), $none);
  $input.on("input", function () {
    const words = this.value.toLowerCase().split(/\s+/).filter(Boolean);
    $toc.toggleClass("filtering", words.length > 0);
    $toc.find("li").addClass("no-match").each(function () {
      const text = $(this).children("a").text().toLowerCase();
      if (words.every((w) => text.includes(w))) {
        $(this).add($(this).parents("li")).removeClass("no-match");
      }
    });
    $none.prop("hidden", $toc.find("li:not(.no-match)").length > 0);
  });

  // Tooltips
  $("#toc-toggle").attr({ role: "button", "aria-label": "Contents" });
  $("button.modal.lean").attr("title", "Lean declarations");
  $("button.modal:not(.lean)").attr({ title: "Results used", "aria-label": "Results used" });
  $("a.icon.proof").attr("title", "Link to this result");
  $("div.thm_header_extras").filter((_, e) => e.textContent.includes("✓")).attr("title", "Formalized in Lean");
  const tip = (id, text) => {
    const title = document.createElementNS("http://www.w3.org/2000/svg", "title");
    title.textContent = text;
    $(id).attr("role", "button").prepend(title);
  };
  tip("#showmore-minus", "Show less: hide proofs, then text");
  tip("#showmore-plus", "Show more: text, then proofs");

  // Pop-ups close on Escape and on a click outside
  $(document).on("keydown", (e) => { if (e.key === "Escape") $("div.modal-container").hide(); });
  $("div.modal-container").on("click", function (e) { if (e.target === this) $(this).hide(); });
});
