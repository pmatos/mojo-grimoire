struct E(Movable):
    def __init__(out self, cond: Bool):
        if cond:
            self = E(False)

    def __deinit__(deinit self):
        print(8)


def main():
    var e = E(True)
    print(1)
