# ADENDO 62-L — RECUPERAÇÃO após troca de contêiner

Instância construtora (Claude Fable 5.1, Claude Code), sessão `session_01SoPXJpDY3ddGcqWiSeimbQ`. Emitido em **2026-12-13T20:07:42Z** (UTC). Refere-se ao `RELATORIO_62-L.md` (10.687 B, `d25ce0d7048f7188a55ae13dab5c03b1009ebaf5c155d4c99e6f1bd57ea3a578`) e ao candidato `c262bfc335b157b3318ef1764905b427bedb8d54`. **Nenhum Lean foi executado nesta recuperação; nenhum resultado da 62-L foi reexecutado.** O candidato não foi alterado.

## 1. O que aconteceu

Entre a entrega da 62-L (2026-12-12, 23:4x UTC) e a mensagem seguinte da coordenação (2026-12-13), a plataforma substituiu o contêiner desta sessão. O repositório voltou limpo em `ecc2e892f86ee37575785ac92c654ff510534381` (= `zenodo-v61` = `origin/main`), sem ref `stone62`. **Perdido no disco anterior** (nunca enviado ao remoto, por regra da fita): a branch local `stone62` com o commit `c262bfc3…`; o scratchpad inteiro (fontes de ensaio da 62-A e 62-L, logs, evidências, o `RELATORIO_62-L.md` original e o `RELATORIO_62-A-VIABILIDADE.md`); a toolchain Lean 4.15.0; as dependências compiladas da fonte na 60-L (Mathlib e as outras oito). Nada do remoto foi afetado: `main`, as tags e as branches `stone61`/`stone61-doc` estão como antes.

## 2. Originais recuperados (bytes e digests medidos nesta sessão)

| Arquivo | Origem | Bytes | SHA-256 | Referência registrada | Resultado |
|---|---|---:|---|---|---|
| `RELATORIO_62-L.md` | cópia integral devolvida pela coordenação (`a00fce2a-RELATORIO_62-L.md`) | 10.687 | `d25ce0d7048f7188a55ae13dab5c03b1009ebaf5c155d4c99e6f1bd57ea3a578` | mesma, anunciada na entrega da 62-L | **idêntico ao original**; reconstituição dispensada |
| `stone62_candidate.bundle` | `RESGATE_62-L_PARA_FABLE.zip` | 15.102 | `d0de268ed963c9f47b704a5cb838e0b20ba717d530a3229c9f449da54117fefb` | mesma | idêntico |
| `stone62_candidate.diff` | idem | 55.796 | `0347beddfd30dd8040c026c1484420519bd9a903aea608c6bf5dfa4f84748630` | mesma | idêntico |
| `STONE62L_evidence.zip` | idem | 746.622 | `bbca16411d2c2b62b17f5e95a4ac1e7e055803a108134ed3583ab2a3656c3e98` | mesma | idêntico; CRC OK; 49 entradas; manifesto interno 41/41; bundle e diff internos iguais aos avulsos |
| `FITA_JANELA_COMUM_POS_62-L.md` | idem | 6.242 | `aa11f569a400117452027fd8eafb13a30cf09fb3cb386dc7906361b79187e13b` | igual à recebida em 2026-12-10 | idêntica |
| `HISTORICO/PEDRA62_PARA_FABLE_62-L.zip` | idem | 39.226 | `1906f916e7a335736f120bec97b3ac01ad3a7237505d5f8d66dd4d80b568a8f8` | igual ao transporte da 62-L | idêntico (não reexecutado) |
| `BASE/base61.pack` | idem | 2.607.293 | `b729150c9a64e506d88a39277c2f21796aeeef117ebf0bd150353337c57f2987` (conferido pelo roteiro) | — | pack raso da v61 (commit, árvores e blobs; sem histórico anterior, deliberado) |

Transporte `RESGATE_62-L_PARA_FABLE.zip`: 3.413.471 B, `0c7d24659c65d23c7ae2a277639d61fedbc3be3d7b70bf7dbf167d20af771131`; `SHA256SUMS.txt` 8/8 OK. O `RELATORIO_62-A-VIABILIDADE.md` (12.684 B, `b4ab89f7…5101`) e o `STONE62A_evidence.zip` (31.837 B, `4336f8cd…3480`) estão preservados dentro do transporte histórico, não reabertos.

## 3. Restauração do candidato (sem recriá-lo)

`restaurar62.py` lido antes de executar (offline; não baixa, não sobrescreve, não toca no clone principal), executado com `python3 -I` (Python 3.13.18, Git 2.43.0) em destino novo, rc=0. Resultado:
- `candidato62`: branch local `stone62` em **`c262bfc335b157b3318ef1764905b427bedb8d54`**, pai único `ecc2e892…`, raiz `ae040ff826ac1570be094118a494f08ea264d0fd`, `Phase3/` `0c19bd132e64824e01b9a2048cb6f3d93e51b0b1`, `LatticeGauge/` `4234b50e…`; diff base → candidato byte-idêntico ao `stone62_candidate.diff`; 4 caminhos; os três módulos e o lakefile iguais às cópias de `src/` do pacote; manifesto `c376bbe9…1227`; sem remoto, árvore limpa, `fsck` de conectividade OK; cabeçalho `gpgsig` presente (não autenticado). **Congelado.**
- `janela61`: HEAD destacado em `ecc2e892…`, raiz `e24d1d43…`, `Phase3/` `f7e04518…`, manifesto idem, sem remoto, limpo. Bancada da janela comum.

O commit restaurado é o mesmo objeto (mesmo SHA-1, logo mesmos conteúdo, pai, autor, data e assinatura); não foi recriado.

## 4. Precisão sobre o pacote de evidências (não regenerado)

`evidence/signatures_checked.txt` contém 18 dos 19 blocos de `#check @`: no `logs/tests_attempt3.log` a linha 87 (`not_hasLatticeMassGap_signs_four : ∀ (m : ℝ), …`) é impressa pelo Lean **sem** o `@` inicial, por não ter argumentos implícitos, e o extrator da L a ignorou. Os 19 estão íntegros no log (18 com `@` + 1 sem). Já anotado na mensagem de entrega da 62-L; registrado aqui formalmente. O pacote não foi regenerado.

## 5. Distinção de execuções

Todos os resultados numéricos e certificados da 62-L (125 Built / 0 Replayed, 0 erros, 509 `#print axioms`, 114 avisos herdados, 0 nos módulos novos, 10 certificados de teste) são os **registrados nos logs do pacote de 2026-12-12**, produzidos na bancada anterior. Nesta sessão nova não houve compilação Lean do candidato. A QA1 é a reexecução independente.

## 6. Bancada nova (em curso)

Toolchain Lean 4.15.0 (`lean-4.15.0-linux.tar.zst`, 264.855.734 B, `af71a2569a9f68337de2434829b3008cd8e32c436e9cb6bd8c84a2c2ba3585c9`, GitHub Releases) extraída: Lean 4.15.0 (`11651562caae`), Lake 5.0.0-1165156. Rede: cache da Mathlib e `releases.lean-lang.org` negados pela política (403); as nove dependências são resolvidas por git a partir do manifesto fixado (sem `lake update`) e a Mathlib compilada da fonte em `janela61/Phase3`, processo iniciado nesta data (horas). A janela comum só começa com essa bancada pronta; nenhuma importação dos módulos da 62.

HARD STOP deste adendo. Sem commit, push, PR, alteração do candidato ou do remoto.
