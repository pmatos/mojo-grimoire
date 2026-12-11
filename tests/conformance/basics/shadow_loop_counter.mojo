def main():
    var i = 0
    while i < 3:
        var j = i
        i += 1
        if True:
            var i = 100
            print("in", i, j)
    print("out", i)
