struct T(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n



def peek(t: T) -> Int:
    print("peek", t.n)
    return 1


def bump2(mut j: Int, b: Int):
    j += b
    print("bump2", j)


def main():
    var n = 5
    var t = T(0)
    bump2(n[t.n], t.n + 1)
    print(n)
