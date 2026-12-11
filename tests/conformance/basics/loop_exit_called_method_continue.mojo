struct S:
    var n: Int

    def __init__(out self):
        self.n = 1

    def m(self) -> Int:
        var i = 0
        var t = 0
        while i < 3:
            i += 1
            if i == 2:
                continue
            t += i
        return t


def main():
    var s = S()
    print(s.m())
