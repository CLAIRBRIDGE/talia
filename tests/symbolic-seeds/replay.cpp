#include "z3.h"

#include <chrono>
#include <iostream>
#include <memory>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <string_view>

using Clock = std::chrono::steady_clock;

std::string evaluate(Z3_context context, const std::string& command) {
    const char* value = Z3_eval_smtlib2_string(context, command.c_str());
    if (Z3_get_error_code(context) != Z3_OK || !value)
        throw std::runtime_error(value ? value : "Z3 returned no text");
    std::string result(value);
    while (!result.empty() && (result.back() == '\n' || result.back() == '\r'))
        result.pop_back();
    return result;
}

int main(int argc, char** argv) {
    if (argc != 5) return 2;
    const std::string seed(argv[1]);
    const std::string limit(argv[2]);
    const std::string_view reference(argv[3]);
    try {
        std::set<std::size_t> allowed;
        std::istringstream listed(argv[4]);
        for (std::string number; std::getline(listed, number, ',');)
            if (number != "-") allowed.insert(std::stoul(number));
        if (seed.empty() || limit.empty() ||
            seed.find_first_not_of("0123456789") != std::string::npos ||
            limit.find_first_not_of("0123456789") != std::string::npos)
            throw std::runtime_error("seed and limit must be unsigned integers");
        Z3_global_param_set("ctrl_c", "false");
        const Z3_config config = Z3_mk_config();
        const auto context = std::unique_ptr<_Z3_context, decltype(&Z3_del_context)>(
            Z3_mk_context(config), Z3_del_context);
        Z3_del_config(config);
        Z3_set_error_handler(context.get(), nullptr);
        const auto eval = [&](const std::string& command) {
            return evaluate(context.get(), command);
        };
        for (const std::string key : {"smt.random_seed", "sat.random_seed"}) {
            eval("(set-option :" + key + " " + seed + ")");
            if (eval("(get-option :" + key + ")") != seed)
                throw std::runtime_error("Z3 did not retain option " + key);
        }
        std::string command;
        std::string answer;
        std::size_t question = 0;
        while (std::getline(std::cin, command, '\0')) {
            const std::string_view text(command);
            const auto end = text.find_first_of(" \t\r\n)");
            const auto name = text.substr(1, end - 1);
            if (name == "set-option" && text.starts_with("(set-option :timeout ")) {
                eval("(set-option :timeout " + limit + ")");
            } else if (name == "check-sat" || name == "check-sat-assuming") {
                const auto start = Clock::now();
                answer = eval(command);
                const auto ns = std::chrono::duration_cast<std::chrono::nanoseconds>(
                    Clock::now() - start).count();
                if (answer != "sat" && answer != "unsat" && answer != "unknown")
                    throw std::runtime_error("unexpected check answer: " + answer);
                std::string reason = answer == "unknown" ? eval("(get-info :reason-unknown)") : "";
                for (char& character : reason)
                    if (character == '\n' || character == '\r' || character == '\t')
                        character = ' ';
                std::cout << answer << '\t' << ns << '\t' << reason << std::endl;
                const char expected = question < reference.size() ? reference[question] : '?';
                ++question;
                if ((answer == "sat" && expected == 'u') ||
                    (answer == "unsat" && expected == 's'))
                    return 3;
                if (answer == "unknown" && !allowed.contains(question))
                    return 4;
            } else if ((name != "get-model" && name != "get-value") || answer == "sat") {
                eval(command);
            }
        }
        if (!std::cin.eof()) throw std::runtime_error("cannot read SMT commands");
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
