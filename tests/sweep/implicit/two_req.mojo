struct TR(ImplicitlyCopyable):
    var n: Int

    @implicit
    def __init__(out self, n: Int, k: Int):
        self.n = n + k


def main():
    var a: TR = 1
