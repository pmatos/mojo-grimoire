@fieldwise_init
struct S(Movable):
    var x: Int

    def __getitem__(self, i: Bool) -> Int:
        return self.x

def main():
    var List = S(1)
    var Array = 5
    var i = 1
    var x: Array[List[i + 1], 1]
