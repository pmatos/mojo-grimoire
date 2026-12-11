struct S:
    var n: Int

    def __init__(out self):
        self.n = 0

    def total(self) -> Int:
        var i = 0
        var t = 0
        while i < 4:
            i += 1
            if i % 2 == 0:
                continue
            t += i
        return t


def add(a: Int, b: Int) -> Int:
    return a + b


def main():
    print(add(2, 3))
