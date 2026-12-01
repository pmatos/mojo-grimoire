struct Counter(Movable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def clamp(self) -> Int:
        min = self.n
        return min

def main():
    var c = Counter(4)
    print(c.clamp())
