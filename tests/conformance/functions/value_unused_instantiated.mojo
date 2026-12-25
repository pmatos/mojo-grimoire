# Taking `bad` as a value instantiates its body, which holds a wrong literal,
# also where nothing uses the value (#1184, D-0014). Only -O0 rejects it.
def bad() -> Int:
    var k: Int = [1, 2]
    return k


def main():
    var f = bad
    print(1)
