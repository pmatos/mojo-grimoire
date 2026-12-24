struct T(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n


def take(var t: T):
    print("take", t.n)


def main():
    var x = T(1)

    def f() {var x}:
        take(x^)
        print(x.n)

    f()
