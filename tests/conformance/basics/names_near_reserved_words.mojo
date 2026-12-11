@fieldwise_init
struct Class(Movable):
    var alias: Int
    var classy: Int
    var _None: Int

struct matchy(Movable):
    var None_: Int
    def __init__(out self, Match: Int):
        self.None_ = Match

def _class(var alias: Int, mut Match: Int) -> Int:
    Match = alias + 1
    return alias

def None_() -> Int:
    return 7

def main():
    var alias = 1
    var classy: Int = 2
    ref _class_ref = classy
    var Match = 0
    var c = Class(alias, _class_ref, None_())
    var m = matchy(c._None)
    print(c.alias, c.classy, c._None, m.None_)
    print(_class(alias, Match), Match)
