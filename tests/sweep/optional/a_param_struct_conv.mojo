struct W(ImplicitlyCopyable):
    var n: Int

    @implicit
    def __init__(out self, n: Int):
        self.n = n


def main():
    var o: Optional[W] = 3
    print(o.value().n)
