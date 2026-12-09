struct M(Movable):
    var f: Bool
    def __init__(out self, f: Bool):
        self.f = f
    def same(self) -> Bool:
        return self.f

def main():
    print(M.same(True))
