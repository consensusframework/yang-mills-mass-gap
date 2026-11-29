# ERRATA_61-L-C1 — correção de redação no §1 do RELATORIO_61-L.md

**Sobre:** `RELATORIO_61-L.md` (10.282 bytes, SHA-256 `03d6888ccbccc4e5749b9962d7dd4cf0320ae955d7b69ac3ac15339e4c0da77f`), §1 "Etapa Zero e custódia".
**Origem:** observação da coordenação (FITA 61, após a QA1), transmitida por Ju; não é descoberta do construtor.
**Natureza:** correção de redação sobre onde a branch existia. O relatório original, o candidato `bbff85082a694d9ca136b488e6d1a6973002c1bf` e a evidência são preservados byte a byte; nenhuma recompilação, nenhum push.
**Data:** 2026-11-29 (UTC).

## O que o §1 diz

"Nenhuma ref `stone61` (local ou remota) antes nem depois; 0 PRs abertos; árvore limpa."

## Redação correta

A ref **remota** `stone61` estava ausente antes e depois da construção. Ao final, a branch **local** `refs/heads/stone61` existia em `bbff85082a694d9ca136b488e6d1a6973002c1bf`.

A frase original, lida à letra, afirma a ausência também da ref local "depois", o que contradiz o próprio §5 do relatório (commit local em `stone61`) e a evidência entregue. A ausência local vale somente para o instante **antes** da criação da branch na Etapa Zero.

## Evidência no pacote `STONE61L_evidence.zip` (`682b476f…a0f1`)

- `evidence/remote_before.txt` — `git ls-remote origin` antes da construção: nenhuma linha `stone61`.
- `evidence/remote_after.txt` — `git ls-remote origin` após o commit local: nenhuma linha `stone61`.
- `git/refs_after.txt` — `git for-each-ref` após o commit: contém `bbff85082a694d9ca136b488e6d1a6973002c1bf commit refs/heads/stone61` (e `refs/heads/stone60-doc`, `refs/heads/stone60`, as refs `origin/*` e as tags).

Reconfirmado nesta errata na bancada: `git rev-parse refs/heads/stone61` = `bbff8508…`; `git ls-remote origin` sem `stone61`.

## Impacto

Nenhum sobre a prova, o candidato, os gates (122 Built / 0 Replayed, 433 certidões, 114 avisos herdados, 0 no módulo) ou o veredito da QA1. Correção documental de uma frase; o relatório original não é reescrito.

HARD STOP.
