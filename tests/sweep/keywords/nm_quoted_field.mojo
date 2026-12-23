struct S:
    var `def`: Int

    def __init__(out self, `def`: Int):
        self.`def` = `def`

    def `for`(self) -> Int:
        return self.`def`


def main():
    var s = S(4)
    print(s.`def`, s.`for`())
    s.`def` = 7
    print(s.`def`)
