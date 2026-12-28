use crate::options::Options;
use crate::top_level::*;
use rustc_driver::{Callbacks, Compilation};
use rustc_interface::interface::Compiler;
use rustc_middle::ty::TyCtxt;
use std::fs::File;
use std::io::Write;

pub struct ToRocq {
    opts: Options,
}

impl ToRocq {
    pub fn new(opts: Options) -> Self {
        ToRocq { opts }
    }
}

fn get_index_rocq_file_content(file_names: Vec<String>) -> String {
    let mut index_content = String::new();

    for file_name in file_names {
        index_content.push_str(&format!(
            "Require Export {}.\n",
            file_name.replace(".rs", "").replace('/', "."),
        ));
    }

    index_content
}

impl Callbacks for ToRocq {
    fn after_expansion<'tcx>(&mut self, compiler: &Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        let crate::options::Options {
            axiomatize,
            with_json,
            ..
        } = self.opts;

        let current_crate_name = tcx.crate_name(rustc_hir::def_id::LOCAL_CRATE);
        let current_crate_name_string = current_crate_name.to_string();

        println!("Compiling crate {current_crate_name_string:}");

        let crate_name = current_crate_name_string.clone();
        let translation = translate_top_level(&tcx, TopLevelOptions { axiomatize });

        let index_path = format!("{crate_name}.v");
        let mut written = Vec::new();
        let write_output = |path: &str, contents: &str| {
            if let Err(error) = std::fs::write(path, contents) {
                compiler
                    .sess
                    .dcx()
                    .fatal(format!("failed to write `{path}`: {error}"));
            }
        };

        for (file_name, module) in translation {
            let rocq_file_name = file_name.replace(".rs", ".v");
            println!("Writing to {rocq_file_name:}");

            let mut file = match File::create(&rocq_file_name) {
                Ok(file) => file,
                // Imported macros can refer to inaccessible standard library paths.
                Err(error) if !module.has_local_source => {
                    println!("Skipping `{rocq_file_name}`: {error}");
                    continue;
                }
                Err(error) => compiler
                    .sess
                    .dcx()
                    .fatal(format!("failed to create `{rocq_file_name}`: {error}")),
            };
            if let Err(error) = file.write_all(module.rocq.as_bytes()) {
                compiler
                    .sess
                    .dcx()
                    .fatal(format!("failed to write `{rocq_file_name}`: {error}"));
            }

            if with_json {
                let json_file_name = file_name.replace(".rs", ".json");
                write_output(&json_file_name, &module.json);
            }
            written.push(file_name);
        }

        compiler.sess.dcx().abort_if_errors();
        // A standalone source can already have the crate's name. Never overwrite it.
        let index_is_module = std::fs::canonicalize(&index_path).is_ok_and(|index| {
            written.iter().any(|name| {
                std::fs::canonicalize(name.replace(".rs", ".v")).is_ok_and(|path| path == index)
            })
        });
        if !index_is_module {
            write_output(&index_path, &get_index_rocq_file_content(written));
        }

        if self.opts.in_cargo {
            Compilation::Continue
        } else {
            Compilation::Stop
        }
    }
}
