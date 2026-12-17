@fieldwise_init
struct Readout(Movable):
    var text: String

    def __getitem__(mut self, i: Int) -> Int:
        self.text += String(9)
        return i

    def __setitem__(mut self, i: Int, v: Int):
        self.text = String(v)

@fieldwise_init
struct Snapshot(Movable):
    var before: String
    var first: Int
    var between: String
    var second: Int
    var after: String

def main():
    var r = Readout(String(12))
    var p = Snapshot(r.text, r[6], r.text, r[7], r.text)
    print(p.before, p.first, p.between, p.second, p.after, r.text)
