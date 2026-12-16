@fieldwise_init
struct S(Movable):
    var x: Int

    def __getitem__(self, i: Bool) -> Int:
        return self.x

def main():
    var List = S(1)
    var Array = range(5)
    var i = True
    var x: Array[List[True], 1]
