struct P(Movable):
    var x: Int

    def __init__(out self, x: Int):
        self.x = x

    def __del__(deinit self):
        print("del", self.x)


def pick(k: Int):
    var a = [P(1), P(2)]
    if k == 1:
        var c = a^.concat([P(3)])
        print(len(c))
    print("end", k)


def main():
    pick(0)
    pick(1)
