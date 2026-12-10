def f(k: Int) -> Int:
    return 1


def f(k: Bool) -> Bool:
    return False


def main():
    var b = f(True)
    if not b:
        print(f(3))
