def bad() -> Int:
    var k: Int = [1, 2]
    return k


def inner() -> Int:
    return bad()


def outer(flag: Bool) -> Int:
    if flag:
        return inner()
    return 0


def main():
    print(outer(True))
