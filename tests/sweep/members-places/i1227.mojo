struct T(Copyable):
    var n: Int

    def __init__(out t: T, k: Int):
        t.n = k


def main():
    var u = T(7)
    print(u.n)
