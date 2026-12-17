@echo off
if not defined VSCMD_VER call "C:\Program Files\Microsoft Visual Studio\2022\Community\VC\Auxiliary\Build\vcvars64.bat" >nul
if errorlevel 1 exit /b 1
if not exist cache mkdir cache
cl.exe /nologo /std:c++17 /EHsc /O2 /fp:precise /LD /Focache\selector.obj selector.cpp /link /OUT:cache\selector.dll /IMPLIB:cache\selector.lib
