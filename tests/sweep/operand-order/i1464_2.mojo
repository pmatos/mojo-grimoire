struct R(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, mut k: Int) -> Int:
        k += 1
        return k


def main():
    var k = 1
    var r = R()
    print(r[[k]])
    print(k)
