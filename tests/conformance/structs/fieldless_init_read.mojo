struct E(Movable):
    def __init__(out self, early: Bool):
        if early:
            return
        see(self)


def see(x: E):
    print(7)


def main():
    var a = E(True)
    var b = E(False)
    print(1)
