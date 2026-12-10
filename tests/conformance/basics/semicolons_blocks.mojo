def main():
    var i = 0
    while i < 3:
        i += 1; print(i)
    while i < 6: i += 1; print(i);
    var x = 1
    if x == 1: print(10); print(11)
    else: print(12); print(13)
    if x == 2: print(14); print(15)
    elif x == 1: print(16); x = 2;
    else: print(17);
    if x == 2: pass;
    if x == 2:
        print(18); x = 3
        print(x);
    print(x)
