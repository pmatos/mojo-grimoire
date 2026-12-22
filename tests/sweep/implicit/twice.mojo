struct TW(ImplicitlyCopyable):
    var n: Int

    @implicit
    @implicit
    def __init__(out self, n: Int):
        self.n = n


def main():
    var a: TW = 1
    print(a.n)
