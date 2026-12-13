@fieldwise_init
struct R(TrivialRegisterPassable):
    var a: List[M]

    def __init__(out self, var a: List[M]):
        self.a = a^


struct M(Movable):
    var x: Int


def main():
    pass
