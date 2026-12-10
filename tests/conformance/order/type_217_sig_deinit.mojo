def f(x: List[Bad]):
    pass

struct Other(Copyable):
    var a: Int
    var a: Int

struct Bad(TrivialRegisterPassable):
    var x: Int
    def __deinit__(deinit self):
        pass

def main():
    pass
