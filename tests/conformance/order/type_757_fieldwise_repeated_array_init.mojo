@fieldwise_init
struct R(Movable):
    var a: Array[M, 1]

    def __init__(out self, var a: Array[M, 1]):
        self.a = a^


struct M(Movable):
    var x: Int

    def __init__(self):
        pass


def main():
    pass
