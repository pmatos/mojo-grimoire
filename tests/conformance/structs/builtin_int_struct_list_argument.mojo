struct Int(Movable):
    var b: Bool
    def __init__(out self, b: Bool):
        self.b = b
def first(a: List[Int]) -> Bool:
    return a[0].b
def main():
    var l: List[Int] = []
    l.append(Int(True))
    print(first(l))
