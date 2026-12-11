def never_taken() -> Bool:
    return False


def f(k: Int) -> Int:
    return 1


def f(k: Bool) -> Int:
    return 2


def main():
    var a = 0
    while f(a) == 1 and a < 3:
        if never_taken(): continue
        a += 1
    print(a)
