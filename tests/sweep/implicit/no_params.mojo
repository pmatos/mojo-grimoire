struct NP(ImplicitlyCopyable):
    var n: Int

    @implicit
    def __init__(out self):
        self.n = 1


def main():
    var a: NP = 1
