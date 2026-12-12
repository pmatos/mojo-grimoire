@fieldwise_init
struct R(Movable):
    var a: List[M]

    def __init__(out self, var a: List[M]):
        self.a = a^


struct M(Nope):
    var x: Int


def main():
    pass
