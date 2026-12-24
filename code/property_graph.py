#!/usr/bin/env python3
"""Generate a Lean property graph manifest from its YAML description."""

import argparse
import json
from pathlib import Path, PurePosixPath
import re
import sys
from urllib.parse import quote

import yaml


REPOSITORY = "https://github.com/opentanuki/lean-proofs"
PREVIEW_PROJECT = "../../../machine-proofs"
PUBLISHED_PROJECT = "../../checkouts/lean-proofs"
SLUG = re.compile(r"[a-z0-9]+(?:-[a-z0-9]+)*")
GRAPH_ID = re.compile(r"G(?:[0-9]{6}|[1-9][0-9]{6,})")


def check_fields(value, location, required, optional=()):
    if not isinstance(value, dict) or any(not isinstance(key, str) for key in value):
        raise ValueError(f"{location} must be a mapping with string keys")
    missing = sorted(set(required) - value.keys())
    unknown = sorted(value.keys() - set(required) - set(optional))
    if missing or unknown:
        raise ValueError(f"{location} has missing fields {missing} and unknown fields {unknown}")


def text(value, location):
    if not isinstance(value, str) or not value.strip():
        raise ValueError(f"{location} must be a nonempty string")
    return value


def sequence(value, location):
    if not isinstance(value, list):
        raise ValueError(f"{location} must be a list")
    return value


def unique(values, location):
    if len(set(values)) != len(values):
        raise ValueError(f"{location} contains duplicates")
    return values


def strings(value, location):
    return unique([text(item, location) for item in sequence(value, location)], location)


def slug(value, location):
    if not SLUG.fullmatch(text(value, location)):
        raise ValueError(f"{location} must be a lowercase slug")
    return value


def source_path(value, location):
    path = PurePosixPath(text(value, location))
    if not path.parts or path.is_absolute() or ".." in path.parts or "\\" in value:
        raise ValueError(f"{location} must be a path relative to the Lean repository")
    return path.as_posix()


def statement(node, location, shared_source, rev):
    required = ("id", "title", "informal", "statement")
    optional = ("witness", "certificate", "hypotheses", "source", "sources", "catalogue")
    check_fields(node, location, required, optional)
    result = {key: text(node[key], f"{location}.{key}") for key in required}
    slug(result["id"], f"{location}.id")
    if node.get("witness") is not None:
        result["witness"] = text(node["witness"], f"{location}.witness")
    if "certificate" in node:
        where = f"{location}.certificate"
        if "witness" in result:
            raise ValueError(f"{location} has both a witness and a certificate")
        certificate = node["certificate"]
        check_fields(certificate, where, ("formula", "dimacs", "format"), ("proof",))
        result["certificate"] = {
            "formula": text(certificate["formula"], f"{where}.formula"),
            "dimacs": text(certificate["dimacs"], f"{where}.dimacs"),
            "format": slug(certificate["format"], f"{where}.format"),
        }
        if "proof" in certificate:
            result["certificate"]["proof"] = text(certificate["proof"], f"{where}.proof")

    sources = []
    path = source_path(node["source"], f"{location}.source") if "source" in node else shared_source
    if path is not None:
        source = {"label": f"Lean source {path}"}
        if rev is not None:
            source["url"] = f"{REPOSITORY}/blob/{rev}/{quote(path)}"
        sources.append(source)
    for index, source in enumerate(sequence(node.get("sources", []), f"{location}.sources")):
        where = f"{location}.sources[{index}]"
        check_fields(source, where, ("label",), ("url",))
        sources.append({key: text(source[key], f"{where}.{key}") for key in ("label", "url")
                        if key in source})
    if sources:
        result["sources"] = sources

    for key in ("catalogue", "hypotheses"):
        values = strings(node.get(key, []), f"{location}.{key}")
        if values:
            result[key] = values
    return result


def definition(node, location):
    required = ("id", "title", "declaration", "informal")
    check_fields(node, location, required)
    result = {key: text(node[key], f"{location}.{key}") for key in required}
    slug(result["id"], f"{location}.id")
    return result


def build_manifest(description, rev=None):
    """Build the preview manifest or the manifest for a pinned Git revision."""
    check_fields(description, "graph", ("id", "slug", "title", "lean", "nodes"), ("source", "definitions"))
    if not GRAPH_ID.fullmatch(text(description["id"], "graph.id")):
        raise ValueError("graph.id must be an Open TANUKI graph identifier such as G000001")
    slug(description["slug"], "graph.slug")
    title = text(description["title"], "graph.title")
    if rev is not None and not re.fullmatch(r"[0-9a-f]{40}", rev):
        raise ValueError("--rev must be a full lowercase Git commit ID")

    config = description["lean"]
    check_fields(config, "lean", ("modules",), ("project", "allowed_axioms", "review_packages"))
    preview = text(config.get("project", PREVIEW_PROJECT), "lean.project")
    modules = strings(config["modules"], "lean.modules")
    if not modules:
        raise ValueError("lean.modules must name at least one Lean module")
    lean = {"project": PUBLISHED_PROJECT if rev is not None else preview, "modules": modules}
    for key in ("allowed_axioms", "review_packages"):
        if key in config:
            lean[key] = strings(config[key], f"lean.{key}")
    if rev is not None:
        lean["repository"] = {"url": REPOSITORY, "rev": rev}

    shared_source = source_path(description["source"], "graph.source") if "source" in description else None
    nodes = [statement(node, f"nodes[{index}]", shared_source, rev)
             for index, node in enumerate(sequence(description["nodes"], "nodes"))]
    if not nodes:
        raise ValueError("nodes must list at least one statement node")
    definitions = [definition(node, f"definitions[{index}]")
                   for index, node in enumerate(sequence(description.get("definitions", []), "definitions"))]
    unique([node["id"] for node in nodes + definitions], "node identifiers")
    for entries, field in ((nodes, "statement"), (nodes, "witness"), (definitions, "declaration")):
        unique([node[field] for node in entries if field in node], f"{field} names")

    manifest = {"schema_version": 1, "title": title, "lean": lean}
    if definitions:
        manifest["definitions"] = definitions
    manifest["nodes"] = nodes
    return manifest


def main():
    parser = argparse.ArgumentParser(
        description=__doc__,
        epilog="Use the manifest’s lean, nodes, and definitions fields in YAML together with the graph id "
               "and slug. An optional source path adds Lean citations. Project paths default to the "
               "proof-graphs directory layout. Set lean.project to override the preview path.",
    )
    parser.add_argument("description", type=Path, help="YAML graph description")
    parser.add_argument("-o", "--output", type=Path, help="manifest path (default is standard output)")
    parser.add_argument("--rev", help="full commit ID pinned by projects/lean-proofs/project.yml")
    args = parser.parse_args()
    try:
        description = yaml.safe_load(args.description.read_text(encoding="utf-8"))
        manifest = build_manifest(description, args.rev)
        payload = json.dumps(manifest, ensure_ascii=False, indent=1) + "\n"
        if args.output is None:
            sys.stdout.write(payload)
        else:
            args.output.write_text(payload, encoding="utf-8")
    except (OSError, ValueError, yaml.YAMLError) as error:
        parser.error(f"{args.description}: {error}")


if __name__ == "__main__":
    main()
