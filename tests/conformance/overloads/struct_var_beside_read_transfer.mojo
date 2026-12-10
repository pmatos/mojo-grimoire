struct S(Copyable):
    var v: Int

    def __init__(out self):
        self.v = 1


def f(var s: S) -> Int:
    return 1


def f(s: S) -> Int:
    return 2


def main():
    var s = S()
    print(f(s), f(S()), f(s^))
