# ERRATA 63-P-C1 — cobertura do manifesto interno de `STONE63P_evidence.zip`

**Data:** 2026-12-15 21:11 UTC (fuso UTC). **Autor:** o construtor que executou a FITA 63-P (integração do PR #53).
**Natureza:** correção exclusivamente documental à linha de entregáveis do §5 do `RELATORIO_63-P.md` (5.915 B, SHA-256
`810456a4755fbb0aef510d1f44383b86c3f5a5838ef04e30a660f8895aced127`) e à mensagem de entrega correspondente.
Nenhum original é editado ou recomprimido; o ZIP é preservado como entregue.

## Observação
O `RELATORIO_63-P.md` §5 e a mensagem de entrega dizem: “`STONE63P_evidence.zip` (38 arquivos + manifesto 38/38 sem
auto-inclusão; 52 entradas)”. A contagem de arquivos e a afirmação implícita de cobertura exata estão erradas.

## O que a evidência mostra (conferido diretamente no ZIP, 149.034 B, SHA-256 `e7cf23010bc528adaee66996f8439ed86011350d5b5ba11bc86a6140c6a0f0f3`, idêntico ao original em custódia)
- **52 entradas = 40 arquivos + 12 diretórios** (não 38 arquivos + manifesto).
- O manifesto `STONE63P_evidence/SHA256SUMS.txt` tem **38 entradas válidas**, todas conferem.
- Além do próprio manifesto, há **um arquivo não listado**: `STONE63P_evidence/custody/SHA256SUMS.txt`, 1.737 B, SHA-256
  `25d3178a9890a4ab7cf979fbc3b91397290510b59a0b58520f84c59dc71a9c03`. Cobertura do manifesto principal sobre os demais
  arquivos: **38 de 39**, não exata.
- Esse arquivo é a **cópia do manifesto do transporte 63-P de Ju** (`PEDRA63_PARA_FABLE_63-P.zip`, SHA-256
  `cdfc7be6fbff487388206fc3b6115298373e362fe1f5c19ea4d61a7548542c15`), copiada para a pasta `custody/` como registro de
  custódia. É byte-idêntica a `CONTROLE/manifesto_transporte_63-P.txt` fornecido pela coordenação (19 entradas). Este confronto
  é da **cópia** contra a referência da coordenação; a verificação histórica do transporte completo (19/19, cobertura exata)
  foi feita na 63-P e consta de `custody/custody_check.txt`, mas o transporte em si não está aninhado no ZIP.

## Causa
O comando de empacotamento gerou o manifesto com `find STONE63P_evidence -type f ! -name SHA256SUMS.txt`, isto é, excluiu
**todo arquivo cujo basename é `SHA256SUMS.txt`**, e não apenas o manifesto de saída pelo seu caminho completo. A cópia
aninhada em `custody/` foi por isso omitida da lista. Evidência: o único arquivo não listado tem exatamente esse basename; os
38 listados são todos os demais arquivos.

## Redação corrigida (§5 do relatório e mensagem de entrega)
“`STONE63P_evidence.zip`: 52 entradas = 40 arquivos + 12 diretórios; manifesto interno `STONE63P_evidence/SHA256SUMS.txt`
com 38 entradas, todas conferem; cobertura 38 de 39 arquivos — não cobre `custody/SHA256SUMS.txt` (1.737 B, `25d3178a…`),
que é a cópia do manifesto do transporte 63-P e foi conferida à parte contra a referência da coordenação.”

## Impacto
Exclusivamente documental (contagem e cobertura do pacote de evidências). **Nenhum efeito** sobre os dois logs de CI (533 e
534, hashes inalterados e verificados 21/21), sobre o merge H = `45951349df8d6e239084e5d4dc4dae240a1c4d8f`, sobre os
pareceres (QA1, Kimi) ou sobre o candidato C. Nos pacotes futuros, o manifesto será gerado fora da árvore empacotada,
excluindo somente o manifesto de saída pelo caminho completo.
