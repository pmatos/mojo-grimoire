struct DE(ImplicitlyCopyable):
    var n: Int

    @implicit(deprecated=True)
    def __init__(out self, n: Int):
        self.n = n


def main():
    var a: DE = 1
    print(a.n)
