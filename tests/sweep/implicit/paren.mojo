struct PA(ImplicitlyCopyable):
    var n: Int

    @implicit()
    def __init__(out self, n: Int):
        self.n = n


def main():
    var a: PA = 1
    print(a.n)
