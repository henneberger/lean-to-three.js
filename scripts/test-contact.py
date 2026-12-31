"""Run with a Vite development server and Playwright with Chromium installed."""
from pathlib import Path
import os
import sys
from playwright.sync_api import sync_playwright

probe = Path(__file__).with_name("contact-probe.js").read_text()
url = sys.argv[1] if len(sys.argv) > 1 else "http://127.0.0.1:5173/"

def instrument(route):
    response = route.fetch()
    marker = "  menu.onchange = enter;"
    assert marker in response.text()
    route.fulfill(response=response, body=response.text().replace(marker, probe + marker))

with sync_playwright() as playwright:
    browser = playwright.chromium.launch(executable_path=os.getenv("CHROME_BIN"), args=["--enable-webgl", "--ignore-gpu-blocklist", "--use-gl=angle", "--use-angle=metal"] if sys.platform=="darwin" else [])
    page = browser.new_page(viewport={"width":1280,"height":800})
    errors = []
    page.on("pageerror", lambda err: errors.append(str(err)))
    page.route("**/src/explore.js*", instrument)
    page.goto(url)
    assert not errors, errors
    for x,z in [(0.25,1.35), (3.48,2.65)]:
        page.locator("#play-character").click()
        result = page.evaluate(f"measureApproach({x},{z})")
        print(result, flush=True)
        assert result["gap_mm"] < 1 and 0.0001 in result["blocked"]
        page.keyboard.press("Escape")
    for index,count in enumerate([6,2,2]):
        page.locator("#scene-tabs button").nth(index).click()
        for _ in range(count):
            page.keyboard.press("c")
            name, distance = page.evaluate("exercise()")
            print(name, distance, flush=True)
            assert distance > .1
        page.keyboard.press("Escape")
    assert not errors, errors
    browser.close()
