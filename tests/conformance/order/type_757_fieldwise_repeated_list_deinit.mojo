@fieldwise_init
struct R(Movable):
    var a: List[M]

    def __init__(out self, var a: List[M]):
        self.a = a^

    def __deinit__(deinit self):
        pass


struct M(Movable):
    var x: Int

    def __init__(self):
        pass


def main():
    pass
