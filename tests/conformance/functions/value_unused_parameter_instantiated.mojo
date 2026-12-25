# An argument that names `bad` instantiates its body, also where the callee does
# not use its parameter (#1184, D-0014). Only -O0 rejects it.
def bad() -> Int:
    var k: Int = [1, 2]
    return k


def take(f: def() thin -> Int):
    pass


def main():
    take(bad)
    print(1)
